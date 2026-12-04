import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17327_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 9]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [13, 11]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 14]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17327_aux

theorem PEqualNP.Outside.L_lib_17327 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376093494350752428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17327_aux.witness, PEqualNP.Outside.L_lib_17327_aux.basis, by decide, ?_⟩
  decide +kernel
