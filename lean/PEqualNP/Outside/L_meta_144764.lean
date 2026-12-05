import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144764_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144764_aux

theorem PEqualNP.Outside.L_meta_144764 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8355149223161983987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144764_aux.witness, PEqualNP.Outside.L_meta_144764_aux.basis, by decide, ?_⟩
  decide +kernel
