import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148574_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148574_aux

theorem PEqualNP.Outside.L_meta_148574 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13513256877005768840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148574_aux.witness, PEqualNP.Outside.L_meta_148574_aux.basis, by decide, ?_⟩
  decide +kernel
