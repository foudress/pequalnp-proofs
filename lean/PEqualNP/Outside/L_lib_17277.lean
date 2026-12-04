import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17277_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.and, [10, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [12, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17277_aux

theorem PEqualNP.Outside.L_lib_17277 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18370177038029719693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17277_aux.witness, PEqualNP.Outside.L_lib_17277_aux.basis, by decide, ?_⟩
  decide +kernel
