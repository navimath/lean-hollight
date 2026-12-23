/* Map from dk/lp symbols on the right to Lean expressions on the left:
The declarations of dk/lp symbols are removed and their occurrences are
replaced by the given Lean expressions. */

// builtin "<lean_exp>" = <lp_symbol> 

// primitive types
// HOL-Light types are never empty: they are mapped to bundled nonempty types.
// The universe level is fixed so that the fields of the record HOLTheory are
// not universe polymorphic.
builtin "NonemptyType.{0}" ≔ Set;
builtin "el" ≔ el;
builtin "Prop" ≔ bool;
builtin "arr" ≔ fun;
builtin "imp" ≔ ⇒;
builtin "FORALL" ≔ ∀;
