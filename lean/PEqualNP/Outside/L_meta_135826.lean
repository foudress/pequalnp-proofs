import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135826.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
      ⟨GateOp.or, [6, 10]⟩,
      ⟨GateOp.or, [9, 6]⟩,
      ⟨GateOp.or, [4, 7]⟩,
      ⟨GateOp.and, [12, 14]⟩,
      ⟨GateOp.and, [12, 7]⟩,
      ⟨GateOp.or, [2, 1]⟩,
      ⟨GateOp.or, [5, 13]⟩,
      ⟨GateOp.and, [15, 19]⟩,
      ⟨GateOp.or, [17, 0]⟩,
      ⟨GateOp.or, [15, 18]⟩,
      ⟨GateOp.and, [22, 8]⟩,
      ⟨GateOp.or, [16, 20]⟩,
      ⟨GateOp.not, [9]⟩,
      ⟨GateOp.or, [18, 12]⟩,
      ⟨GateOp.or, [21, 23]⟩,
      ⟨GateOp.and, [25, 27]⟩,
      ⟨GateOp.or, [28, 24]⟩], 29⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma notBound : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.L_meta_135826.Wit

open PEqualNP.Outside.L_meta_135826.Wit in
theorem PEqualNP.Outside.L_meta_135826 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2502750519 (6 * i.val + j.val)) C) :=
  ⟨wit, legal, earlier, notBound, by decide, by decide +kernel⟩
