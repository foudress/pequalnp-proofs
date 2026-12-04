import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145958_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145958_aux

theorem PEqualNP.Outside.L_meta_145958 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081145381250727935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145958_aux.witness, PEqualNP.Outside.L_meta_145958_aux.basis, by decide, ?_⟩
  decide +kernel
