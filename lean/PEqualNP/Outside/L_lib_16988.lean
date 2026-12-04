import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16988_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [4, 9]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [5, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16988_aux

theorem PEqualNP.Outside.L_lib_16988 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216960109268296960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16988_aux.witness, PEqualNP.Outside.L_lib_16988_aux.basis, by decide, ?_⟩
  decide +kernel
