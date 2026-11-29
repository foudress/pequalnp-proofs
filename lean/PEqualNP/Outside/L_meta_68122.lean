import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68122

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [10, 6]⟩,
    ⟨GateOp.or, [12, 8]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.or, [12, 11]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [19, 9]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [22, 8]⟩,
    ⟨GateOp.and, [5, 23]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 21]⟩,
    ⟨GateOp.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_68122

open PEqualNP.Outside.L_meta_68122 in
theorem PEqualNP.Outside.L_meta_68122 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40177502741 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
