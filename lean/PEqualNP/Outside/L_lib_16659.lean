import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16659_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16659_aux

theorem PEqualNP.Outside.L_lib_16659 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13859233769066935295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16659_aux.witness, PEqualNP.Outside.L_lib_16659_aux.basis, by decide, ?_⟩
  decide +kernel
