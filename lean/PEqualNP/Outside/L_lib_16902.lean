import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16902_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [10, 14]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16902_aux

theorem PEqualNP.Outside.L_lib_16902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239597101962030796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16902_aux.witness, PEqualNP.Outside.L_lib_16902_aux.basis, by decide, ?_⟩
  decide +kernel
