import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70089

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [10, 4]⟩,
    ⟨GateOp.or, [8, 12]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_70089

open PEqualNP.Outside.L_meta_70089 in
theorem PEqualNP.Outside.L_meta_70089 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739495 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
