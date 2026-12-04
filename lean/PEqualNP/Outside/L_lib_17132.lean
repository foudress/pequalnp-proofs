import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17132_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [4, 10]⟩,
    ⟨.or, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [11, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17132_aux

theorem PEqualNP.Outside.L_lib_17132 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1536522259034224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17132_aux.witness, PEqualNP.Outside.L_lib_17132_aux.basis, by decide, ?_⟩
  decide +kernel
