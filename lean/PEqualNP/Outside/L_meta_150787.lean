import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150787_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 4]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150787_aux

theorem PEqualNP.Outside.L_meta_150787 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362220988443394048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150787_aux.witness, PEqualNP.Outside.L_meta_150787_aux.basis, by decide, ?_⟩
  decide +kernel
