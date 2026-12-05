import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161904_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161904_aux

theorem PEqualNP.Outside.L_meta_161904 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432367739274054860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_161904_aux.witness, PEqualNP.Outside.L_meta_161904_aux.basis, by decide, ?_⟩
  decide +kernel
