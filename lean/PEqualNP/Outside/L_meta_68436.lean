import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68436

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [2, 13]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [3, 17]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.or, [17, 7]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [5, 22]⟩,
    ⟨GateOp.or, [15, 1]⟩,
    ⟨GateOp.or, [24, 16]⟩,
    ⟨GateOp.or, [25, 18]⟩,
    ⟨GateOp.or, [26, 20]⟩,
    ⟨GateOp.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_68436

open PEqualNP.Outside.L_meta_68436 in
theorem PEqualNP.Outside.L_meta_68436 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16409575399 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
