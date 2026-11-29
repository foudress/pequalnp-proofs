import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80066

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [11, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.or, [13, 9]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [17, 10]⟩,
    ⟨GateOp.and, [1, 18]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [2, 20]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [3, 22]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [4, 24]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [5, 26]⟩,
    ⟨GateOp.or, [16, 19]⟩,
    ⟨GateOp.or, [28, 21]⟩,
    ⟨GateOp.or, [29, 23]⟩,
    ⟨GateOp.or, [30, 25]⟩,
    ⟨GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80066

open PEqualNP.Outside.L_meta_80066 in
theorem PEqualNP.Outside.L_meta_80066 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50802748923 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
