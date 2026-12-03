import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135820.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit :=
  ⟨[⟨GateOp.or, [11, 4]⟩,
      ⟨GateOp.or, [7, 3]⟩,
      ⟨GateOp.and, [10, 1]⟩,
      ⟨GateOp.and, [8, 0]⟩,
      ⟨GateOp.or, [14, 8]⟩,
      ⟨GateOp.or, [1, 4]⟩,
      ⟨GateOp.or, [13, 15]⟩,
      ⟨GateOp.and, [18, 12]⟩,
      ⟨GateOp.or, [10, 1]⟩,
      ⟨GateOp.or, [17, 9]⟩,
      ⟨GateOp.or, [20, 19]⟩,
      ⟨GateOp.or, [21, 18]⟩,
      ⟨GateOp.not, [22]⟩,
      ⟨GateOp.or, [16, 24]⟩,
      ⟨GateOp.and, [25, 23]⟩], 26⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

end PEqualNP.Outside.L_meta_135820.Wit

open PEqualNP.Outside.L_meta_135820.Wit in
theorem PEqualNP.Outside.L_meta_135820 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11496367374 (6 * i.val + j.val)) C) :=
  ⟨wit, legal, earlier, by decide, by decide +kernel⟩
