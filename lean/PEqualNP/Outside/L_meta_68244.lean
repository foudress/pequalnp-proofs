import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68244

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [15, 12]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.or, [17, 13]⟩,
    ⟨GateOp.or, [8, 13]⟩,
    ⟨GateOp.or, [6, 12]⟩,
    ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [2, 18]⟩,
    ⟨GateOp.and, [4, 19]⟩,
    ⟨GateOp.and, [5, 20]⟩,
    ⟨GateOp.or, [21, 22]⟩,
    ⟨GateOp.or, [26, 23]⟩,
    ⟨GateOp.or, [27, 3]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_68244

open PEqualNP.Outside.L_meta_68244 in
theorem PEqualNP.Outside.L_meta_68244 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12180233114 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
