import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141564_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141564_aux

theorem PEqualNP.Outside.L_meta_141564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838262923008199680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141564_aux.witness, PEqualNP.Outside.L_meta_141564_aux.basis, by decide, ?_⟩
  decide +kernel
