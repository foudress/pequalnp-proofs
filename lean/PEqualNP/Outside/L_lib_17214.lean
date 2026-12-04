import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [8, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [3, 10]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [12, 2]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17214_aux

theorem PEqualNP.Outside.L_lib_17214 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17348135514140832563 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17214_aux.witness, PEqualNP.Outside.L_lib_17214_aux.basis, by decide, ?_⟩
  decide +kernel
