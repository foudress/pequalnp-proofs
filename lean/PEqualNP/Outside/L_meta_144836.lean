import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144836_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [4]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144836_aux

theorem PEqualNP.Outside.L_meta_144836 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958994810503168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144836_aux.witness, PEqualNP.Outside.L_meta_144836_aux.basis, by decide, ?_⟩
  decide +kernel
