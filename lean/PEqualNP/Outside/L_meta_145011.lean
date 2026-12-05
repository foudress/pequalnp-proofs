import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145011_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145011_aux

theorem PEqualNP.Outside.L_meta_145011 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14465782733441384640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145011_aux.witness, PEqualNP.Outside.L_meta_145011_aux.basis, by decide, ?_⟩
  decide +kernel
