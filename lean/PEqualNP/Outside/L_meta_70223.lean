import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70223

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [4, 13]⟩,
    ⟨GateOp.or, [14, 15]⟩,
    ⟨GateOp.or, [18, 16]⟩,
    ⟨GateOp.or, [19, 17]⟩], 20⟩

end PEqualNP.Outside.L_meta_70223

open PEqualNP.Outside.L_meta_70223 in
theorem PEqualNP.Outside.L_meta_70223 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803873 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
