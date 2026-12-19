"""Run the live command-line tests against built binaries, treating any skip as a failure."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / ".lake/build/bin"


class ProofToolTests(unittest.TestCase):
    def check_proof(self, command, files, proof, accepted, rejected):
        with tempfile.TemporaryDirectory() as directory:
            for name, text in files.items():
                Path(directory, name).write_text(text)
            for valid, conclusion in [(True, accepted), (False, rejected)]:
                with self.subTest(conclusion=conclusion):
                    Path(directory, "proof.pbp").write_text(proof.format(conclusion))
                    result = subprocess.run(
                        [BIN / command[0], *command[1:], "proof.pbp"], cwd=directory,
                        text=True, capture_output=True, timeout=30)
                    self.assertEqual(result.returncode, 0 if valid else 1, result.stdout + result.stderr)
                    self.assertRegex(result.stdout, r"(?m)^s VERIFIED " if valid else r"(?m)^s REJECTED\b")

    def test_veripb_elab(self):
        # VeriPBNames.lean, contraCNF_accepted. Only the sum (constraint 3) is contradictory.
        self.check_proof(
            ["veripb_elab", "--cnf", "input.cnf"], {"input.cnf": "p cnf 1 2\n1 0\n-1 0\n"},
            "pseudo-Boolean proof version 3.0\nf 2;\npol 1 2 +;\noutput NONE;\n"
            "conclusion UNSAT : {};\nend pseudo-Boolean proof;\n", "3", "1")

    def test_pb_graph(self):
        # VeriPBClique.lean, k2p3Text_accepted. The endpoints of the path are nonadjacent.
        self.check_proof(
            ["pb_graph", "iso", "edge.lad", "path.lad"],
            {"edge.lad": "2\n1 1\n1 0\n", "path.lad": "3\n1 1\n2 0 2\n1 1\n"},
            "pseudo-Boolean proof version 3.0\nf 13;\noutput NONE;\n"
            "conclusion SAT : x0_0 ~x0_1 ~x0_2 ~x1_0 {} ;\nend pseudo-Boolean proof;\n",
            "x1_1 ~x1_2", "~x1_1 x1_2")


if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))
    suite = unittest.defaultTestLoader.loadTestsFromNames(sys.argv[1:])
    suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(ProofToolTests))
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    sys.exit(0 if result.wasSuccessful() and not result.skipped else 1)
