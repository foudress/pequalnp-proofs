import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148971_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148971_aux

theorem PEqualNP.Outside.L_meta_148971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361789898862450175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148971_aux.witness, PEqualNP.Outside.L_meta_148971_aux.basis, by decide, ?_⟩
  decide +kernel
