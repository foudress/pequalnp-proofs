import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70192

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.and, [11, 6]⟩,
    ⟨GateOp.and, [10, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [5, 12]⟩,
    ⟨GateOp.or, [15, 13]⟩,
    ⟨GateOp.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_70192

open PEqualNP.Outside.L_meta_70192 in
theorem PEqualNP.Outside.L_meta_70192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770913 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
