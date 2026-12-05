import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141453_aux

theorem PEqualNP.Outside.L_meta_141453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611686014132420608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141453_aux.witness, PEqualNP.Outside.L_meta_141453_aux.basis, by decide, ?_⟩
  decide +kernel
