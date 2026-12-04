import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139297

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.and, [0, 11]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [18, 15]⟩,
    ⟨GateOp.or, [19, 16]⟩,
    ⟨GateOp.or, [20, 17]⟩,
    ⟨GateOp.not, [21]⟩], 22⟩

end PEqualNP.Outside.L_meta_139297

open PEqualNP.Outside.L_meta_139297 in
theorem PEqualNP.Outside.L_meta_139297 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080773 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
