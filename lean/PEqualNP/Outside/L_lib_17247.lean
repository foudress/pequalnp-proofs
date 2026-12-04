import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17247_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [9, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [5, 15]⟩,
    ⟨.or, [14, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17247_aux

theorem PEqualNP.Outside.L_lib_17247 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (38297707689339016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17247_aux.witness, PEqualNP.Outside.L_lib_17247_aux.basis, by decide, ?_⟩
  decide +kernel
