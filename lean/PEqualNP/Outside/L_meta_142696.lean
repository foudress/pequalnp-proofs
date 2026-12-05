import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142696_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142696_aux

theorem PEqualNP.Outside.L_meta_142696 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196768366456166399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142696_aux.witness, PEqualNP.Outside.L_meta_142696_aux.basis, by decide, ?_⟩
  decide +kernel
