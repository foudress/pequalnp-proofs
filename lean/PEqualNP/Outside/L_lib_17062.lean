import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 14]⟩,
    ⟨.and, [15, 12]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17062_aux

theorem PEqualNP.Outside.L_lib_17062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9217320232512275520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17062_aux.witness, PEqualNP.Outside.L_lib_17062_aux.basis, by decide, ?_⟩
  decide +kernel
