import pathlib
import tempfile
import unittest

from closure_matrix import Project


class ClosureSelectionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = pathlib.Path(self.temp.name)
        sources = {"Brent.Shared": "", "Brent.Left": "import Brent.Shared\n",
                   "Brent.Right": "import Brent.Shared\n", "Brent.Extra": "",
                   "LeftAudit": "import Brent.Left\nimport Brent.Extra\n",
                   "RightAudit": "import Brent.Right\n"}
        self.project = Project(self.root)
        for name, text in sources.items():
            path = self.project.source(name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        self.groups = [{"name": "left", "targets": ["Brent.Left"], "audits": ["LeftAudit"]},
                       {"name": "right", "targets": ["Brent.Right"], "audits": ["RightAudit"]}]

    def selected(self, paths):
        return self.project.matrix(self.groups, set(paths), self.groups)["include"]

    def test_independent_changes_do_not_repeat_other_cones(self):
        self.assertEqual([g["name"] for g in self.selected(["lean/Brent/Left.lean"])], ["left"])

    def test_cumulative_changes_select_all_affected_cones(self):
        selected = self.selected(["lean/Brent/Left.lean", "lean/Brent/Right.lean"])
        self.assertEqual({g["name"] for g in selected}, {"left", "right"})

    def test_shared_dependency_selects_both(self):
        self.assertEqual(len(self.selected(["lean/Brent/Shared.lean"])), 2)

    def test_audit_only_import_is_built_and_watched(self):
        selected = self.selected(["lean/Brent/Extra.lean"])
        self.assertEqual(len(selected), 1)
        self.assertIn("+Brent.Extra", selected[0]["targets"])

    def test_header_comments_and_multiline_imports(self):
        self.project.source("LeftAudit").write_text(
            "/- import Brent.Right -/\npublic import\n Brent.Extra\n")
        self.project.imports.cache_clear()
        selected = self.selected(["lean/Brent/Extra.lean"])
        self.assertEqual([g["name"] for g in selected], ["left"])
        self.assertIn("+Brent.Extra", selected[0]["targets"])
        self.assertNotIn("+Brent.Right", selected[0]["targets"])

    def test_unrelated_changes_select_nothing(self):
        self.assertEqual(self.selected(["README.md"]), [])

    def test_toolchain_change_selects_every_group(self):
        self.assertEqual(len(self.selected(["lean/lean-toolchain"])), 2)

    def test_unknown_base_selects_every_group(self):
        self.assertEqual(len(self.project.matrix(self.groups)["include"]), 2)


if __name__ == "__main__":
    unittest.main()
