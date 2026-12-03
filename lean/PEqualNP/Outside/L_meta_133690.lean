import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133690

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [12, 10]⟩,
    ⟨GateOp.not, [13]⟩,
    ⟨GateOp.or, [15, 14]⟩], 16⟩

end PEqualNP.Outside.L_meta_133690

open PEqualNP.Outside.L_meta_133690 in
theorem PEqualNP.Outside.L_meta_133690 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561391 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
