import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144369_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.and, [3, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144369_aux

theorem PEqualNP.Outside.L_meta_144369 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641274976825536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144369_aux.witness, PEqualNP.Outside.L_meta_144369_aux.basis, by decide, ?_⟩
  decide +kernel
