import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70090

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.not, [15]⟩,
    ⟨GateOp.and, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_70090

open PEqualNP.Outside.L_meta_70090 in
theorem PEqualNP.Outside.L_meta_70090 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9740512 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
