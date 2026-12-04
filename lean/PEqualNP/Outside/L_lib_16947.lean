import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16947_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [1, 12]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [14, 11]⟩,
    ⟨.or, [13, 4]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16947_aux

theorem PEqualNP.Outside.L_lib_16947 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17655733439758713032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16947_aux.witness, PEqualNP.Outside.L_lib_16947_aux.basis, by decide, ?_⟩
  decide +kernel
