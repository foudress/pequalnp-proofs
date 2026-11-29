import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70056

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [5, 4]⟩,
    ⟨GateOp.or, [14, 11]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.and, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70056

open PEqualNP.Outside.L_meta_70056 in
theorem PEqualNP.Outside.L_meta_70056 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9707744 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
