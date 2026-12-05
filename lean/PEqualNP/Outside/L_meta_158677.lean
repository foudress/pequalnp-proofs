import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158677_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.not, [1]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 3]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158677_aux

theorem PEqualNP.Outside.L_meta_158677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086732085015409408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158677_aux.witness, PEqualNP.Outside.L_meta_158677_aux.basis, by decide, ?_⟩
  decide +kernel
