import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147235_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147235_aux

theorem PEqualNP.Outside.L_meta_147235 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4938272343467771016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147235_aux.witness, PEqualNP.Outside.L_meta_147235_aux.basis, by decide, ?_⟩
  decide +kernel
