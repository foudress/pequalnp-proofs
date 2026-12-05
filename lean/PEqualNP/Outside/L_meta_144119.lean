import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144119_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 1]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144119_aux

theorem PEqualNP.Outside.L_meta_144119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382428295168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_144119_aux.witness, PEqualNP.Outside.L_meta_144119_aux.basis, by decide, ?_⟩
  decide +kernel
