import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70033

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [11, 4]⟩,
    ⟨GateOp.and, [10, 12]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [15, 13]⟩], 16⟩

end PEqualNP.Outside.L_meta_70033

open PEqualNP.Outside.L_meta_70033 in
theorem PEqualNP.Outside.L_meta_70033 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673959 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
