import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70104

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [10, 8]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [13, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.and, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_70104

open PEqualNP.Outside.L_meta_70104 in
theorem PEqualNP.Outside.L_meta_70104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9741607 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
