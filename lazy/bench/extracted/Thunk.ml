
module Thunk =
 struct
  type 'x thunk = 'x Lazy.t
 end
