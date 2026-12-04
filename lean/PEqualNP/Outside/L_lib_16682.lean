import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16682_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16682_aux

theorem PEqualNP.Outside.L_lib_16682 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14033923217138295551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16682_aux.witness, PEqualNP.Outside.L_lib_16682_aux.basis, by decide, ?_⟩
  decide +kernel
