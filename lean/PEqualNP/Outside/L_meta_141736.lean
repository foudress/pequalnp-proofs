import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141736_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141736_aux

theorem PEqualNP.Outside.L_meta_141736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (365073334357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141736_aux.witness, PEqualNP.Outside.L_meta_141736_aux.basis, by decide, ?_⟩
  decide +kernel
