import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70553

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [1, 10]⟩,
    ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.and, [12, 8]⟩,
    ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_70553

open PEqualNP.Outside.L_meta_70553 in
theorem PEqualNP.Outside.L_meta_70553 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229601 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
