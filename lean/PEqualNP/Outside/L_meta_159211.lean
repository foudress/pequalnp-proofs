import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [11, 8]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159211_aux

theorem PEqualNP.Outside.L_meta_159211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739658483153851 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159211_aux.witness, PEqualNP.Outside.L_meta_159211_aux.basis, by decide, ?_⟩
  decide +kernel
