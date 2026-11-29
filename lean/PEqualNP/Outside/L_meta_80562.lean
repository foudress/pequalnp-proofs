import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80562

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [15, 16]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [11, 8]⟩,
    ⟨GateOp.and, [0, 21]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [14, 17]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 22]⟩,
    ⟨GateOp.or, [27, 23]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_80562

open PEqualNP.Outside.L_meta_80562 in
theorem PEqualNP.Outside.L_meta_80562 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6468531300 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
