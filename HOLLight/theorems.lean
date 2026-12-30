import HOLLight.theorems.arith
import HOLLight.theorems.bool
import HOLLight.theorems.calc_int
import HOLLight.theorems.calc_num
import HOLLight.theorems.calc_rat
import HOLLight.theorems.cart
import HOLLight.theorems.class
import HOLLight.theorems.define
import HOLLight.theorems.ind_types
import HOLLight.theorems.int
import HOLLight.theorems.iterate
import HOLLight.theorems.lists
import HOLLight.theorems.nums
import HOLLight.theorems.pair
import HOLLight.theorems.real
import HOLLight.theorems.realarith
import HOLLight.theorems.realax
import HOLLight.theorems.sets
import HOLLight.theorems.tactics
import HOLLight.theorems.theorems
import HOLLight.theorems.trivia
import HOLLight.theorems.wf

/-!
# Theorems of the HOL-Light base library

Statements of the theorems of the HOL-Light base library (`hol.ml`) on the
aligned types and functions of `HOLLight.alignment`, automatically translated
with hol2dk and lambdapi, with one file for each HOL-Light file.

The theorems are stated as axioms so that these files are fast to import: the
proofs extracted from HOL-Light are very big. They can be generated and checked
again with the script `reproduce`, which writes them with their proofs in
the directory `tmp/lib-hol/HOLLight/theorems_readable`.
-/
