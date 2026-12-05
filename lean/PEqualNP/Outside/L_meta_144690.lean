import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144690_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144690_aux

theorem PEqualNP.Outside.L_meta_144690 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297818345838739455 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_144690_aux.witness, PEqualNP.Outside.L_meta_144690_aux.basis, by decide, ?_⟩
  decide +kernel
