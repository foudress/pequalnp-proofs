import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167892_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 10]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167892_aux

theorem PEqualNP.Outside.L_meta_167892 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17582039746836627711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167892_aux.witness, PEqualNP.Outside.L_meta_167892_aux.basis, by decide, ?_⟩
  decide +kernel
