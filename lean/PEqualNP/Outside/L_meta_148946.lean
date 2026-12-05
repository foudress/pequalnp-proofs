import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148946_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148946_aux

theorem PEqualNP.Outside.L_meta_148946 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1082276804737434885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148946_aux.witness, PEqualNP.Outside.L_meta_148946_aux.basis, by decide, ?_⟩
  decide +kernel
