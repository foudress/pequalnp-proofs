import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67322

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [0, 13]⟩,
    ⟨GateOp.or, [11, 9]⟩,
    ⟨GateOp.and, [1, 15]⟩,
    ⟨GateOp.and, [2, 10]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.or, [18, 8]⟩,
    ⟨GateOp.and, [3, 19]⟩,
    ⟨GateOp.or, [18, 6]⟩,
    ⟨GateOp.or, [21, 9]⟩,
    ⟨GateOp.and, [4, 22]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [24, 17]⟩,
    ⟨GateOp.or, [25, 20]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 5]⟩], 28⟩

end PEqualNP.Outside.L_meta_67322

open PEqualNP.Outside.L_meta_67322 in
theorem PEqualNP.Outside.L_meta_67322 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68104555043 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
