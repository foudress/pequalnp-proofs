import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170211_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170211_aux

theorem PEqualNP.Outside.L_meta_170211 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365599787422843120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_170211_aux.witness, PEqualNP.Outside.L_meta_170211_aux.basis, by decide, ?_⟩
  decide +kernel
