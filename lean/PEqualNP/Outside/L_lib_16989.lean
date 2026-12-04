import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16989_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.and, [10, 11]⟩,
    ⟨.and, [12, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16989_aux

theorem PEqualNP.Outside.L_lib_16989 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1201335204840262656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16989_aux.witness, PEqualNP.Outside.L_lib_16989_aux.basis, by decide, ?_⟩
  decide +kernel
