import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16719_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [10, 3]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [12, 7]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16719_aux

theorem PEqualNP.Outside.L_lib_16719 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1075811568943369452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16719_aux.witness, PEqualNP.Outside.L_lib_16719_aux.basis, by decide, ?_⟩
  decide +kernel
