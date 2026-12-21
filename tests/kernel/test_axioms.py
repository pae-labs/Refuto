from refuto.kernel.axioms import axioms_of, in_kernel, kernel_query, print_order, verdict


def test_single_line_report():
    out = "'A.b' depends on axioms: [propext, Quot.sound]\n"
    assert axioms_of(out, "A.b") == ["propext", "Quot.sound"]


def test_wrapped_report():
    out = "'A.b' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
    assert axioms_of(out, "A.b") == ["propext", "Classical.choice", "Quot.sound"]


def test_no_axioms():
    assert axioms_of("'A.b' does not depend on any axioms\n", "A.b") == []


def test_missing_or_duplicated_report_is_not_no_axioms():
    assert axioms_of("", "A.b") is None
    assert axioms_of("'A.b' does not depend on any axioms\n" * 2, "A.b") is None


def test_other_declaration_is_ignored():
    out = "'A.bc' depends on axioms: [sorryAx]\n'A.b' does not depend on any axioms\n"
    assert axioms_of(out, "A.b") == []


def test_kernel_query_names_every_declaration():
    q = kernel_query(["X.a", "X.b"])
    assert '["X.a", "X.b"]' in q and "refuto.kernel" in q


def test_in_kernel_needs_exactly_one_true_line():
    assert in_kernel("refuto.kernel\tX\ttrue\n", "X")
    assert not in_kernel("refuto.kernel\tX\tfalse\n", "X")
    assert not in_kernel("refuto.kernel\tX\ttrue\n" * 2, "X")


def test_verdicts():
    assert verdict("'X' depends on axioms: [propext]\nrefuto.kernel\tX\ttrue\n", "X")[0] == "refuted"
    assert verdict("'X' does not depend on any axioms\nrefuto.kernel\tX\ttrue\n", "X")[0] == "refuted"
    sorry = "'X' depends on axioms: [propext, sorryAx]\nrefuto.kernel\tX\ttrue\n"
    assert verdict(sorry, "X")[0] == "not-refuted"
    aborted = "'X' does not depend on any axioms\nrefuto.kernel\tX\tfalse\n"
    assert verdict(aborted, "X")[0] == "error"
    native = "'X' depends on axioms: [Lean.ofReduceBool]\nrefuto.kernel\tX\ttrue\n"
    assert verdict(native, "X")[0] == "error"
    assert verdict("", "X")[0] == "error"


def test_print_order_sorts_as_print_axioms_lists():
    # Lean's Name.lt: fewer components first, then components from the root.
    assert print_order(("Quot.sound", "Classical.choice", "propext")) == ("propext", "Classical.choice", "Quot.sound")
    assert print_order(()) == ()
