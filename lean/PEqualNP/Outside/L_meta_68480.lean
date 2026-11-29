import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68480

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.and, [2, 11]⟩,
    ⟨GateOp.or, [15, 8]⟩,
    ⟨GateOp.or, [18, 10]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [18, 7]⟩,
    ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [25, 17]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_68480

open PEqualNP.Outside.L_meta_68480 in
theorem PEqualNP.Outside.L_meta_68480 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27511883859 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
