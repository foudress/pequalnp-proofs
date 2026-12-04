import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 1]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 9]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.and, [14, 5]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [16, 13]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16443_aux

theorem PEqualNP.Outside.L_lib_16443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9652433651975341124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16443_aux.witness, PEqualNP.Outside.L_lib_16443_aux.basis, by decide, ?_⟩
  decide +kernel
