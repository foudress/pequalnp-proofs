import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80172

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.and, [14, 7]⟩,
    ⟨GateOp.or, [15, 16]⟩,
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [10, 18]⟩,
    ⟨GateOp.or, [19, 1]⟩,
    ⟨GateOp.or, [20, 17]⟩], 21⟩

end PEqualNP.Outside.L_meta_80172

open PEqualNP.Outside.L_meta_80172 in
theorem PEqualNP.Outside.L_meta_80172 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 123015106 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
